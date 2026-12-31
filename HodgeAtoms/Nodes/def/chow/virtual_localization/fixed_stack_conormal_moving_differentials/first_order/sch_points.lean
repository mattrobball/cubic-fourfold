module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.stack_points
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

/-!
# Maps of schemes on the points of their stacks
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- A map of stacks equal to a map of schemes takes the object of a point to the object of the
composite point. -/
theorem app_mapObj_of_eq_sch {N M V : Scheme.{u}} (g : N ⟶ M)
    (τ : StackInGroupoids.Hom (schemeStack N) (schemeStack M))
    (hτ : τ = ofPresheafHom (yoneda.map g)) (a : V ⟶ N) :
    (τ.app ⟨op V⟩).toFunctor.obj (mapObj a) = mapObj (a ≫ g) := by
  subst hτ
  rw [mapObj_eq, mapObj_eq]
  rfl

/-- A map of schemes takes the arrow of a restriction of points to the arrow of the restriction of
the composite points. -/
theorem map_sch_stackArrow {N M V W : Scheme.{u}} (g : N ⟶ M)
    (τ : StackInGroupoids.Hom (schemeStack N) (schemeStack M))
    (hτ : τ = ofPresheafHom (yoneda.map g)) (f : V ⟶ W) (a : V ⟶ N)
    (b : W ⟶ N) (h : f ≫ b = a) :
    (Pseudofunctor.CoGrothendieck.map (F := (schemeStack N).toSchPseudofunctor)
        (G := (schemeStack M).toSchPseudofunctor) τ).map (stackArrow f a b h) ≫
        eqToHom (congrArg (fun y => (⟨W, y⟩ : (schemeStack M).toSchPseudofunctor.CoGrothendieck))
          (app_mapObj_of_eq_sch g τ hτ b)) =
      eqToHom (congrArg (fun x => (⟨V, x⟩ : (schemeStack M).toSchPseudofunctor.CoGrothendieck))
          (app_mapObj_of_eq_sch g τ hτ a)) ≫
        stackArrow f (a ≫ g) (b ≫ g) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) h)) := by
  have key : ∀ (x : (schemeStack M).toSchPseudofunctor.obj ⟨op V⟩)
      (y : (schemeStack M).toSchPseudofunctor.obj ⟨op W⟩) (hx : x = mapObj (a ≫ g))
      (hy : y = mapObj (b ≫ g))
      (k : (⟨V, x⟩ : (schemeStack M).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨W, y⟩), k.base = f →
      k ≫ eqToHom (congrArg (fun y => (⟨W, y⟩ :
          (schemeStack M).toSchPseudofunctor.CoGrothendieck)) hy) =
        eqToHom (congrArg (fun x => (⟨V, x⟩ :
          (schemeStack M).toSchPseudofunctor.CoGrothendieck)) hx) ≫
          stackArrow f (a ≫ g) (b ≫ g)
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) h)) := by
    intro x y hx hy k hk
    subst hx hy
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ (hk.trans (stackArrow_base _ _ _ _).symm)
      (HodgeAtoms.schemeStack_hom_subsingleton _ _ _)
  exact key _ _ (app_mapObj_of_eq_sch g τ hτ a) (app_mapObj_of_eq_sch g τ hτ b) _
    (stackArrow_base f a b h)

end HodgeAtoms
