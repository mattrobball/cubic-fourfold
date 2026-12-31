module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{1}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}

set_option quotPrecheck false
local notation "D(" E ")" => TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E)
local notation "pair(" r ", " c ")" =>
  (⟨(c).base, ⟨(Discrete.mk r, (c).fiber.snd.base), (c).fiber, Iso.refl _⟩⟩ :
    (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd R X) (totalStackProj _) ≫
        totalStackProj _)).CoGrothendieck)

/-- A morphism of total stacks carries the product point of a scalar and an action point to the
product point of the scalar and the image. -/
theorem scalarMultiply_obj_map (m : P ⟶ Q) (c : (D(P)).CoGrothendieck) (r : R.obj (op c.base)) :
    (map (scalarMultiply (R := R) (P := Q))).obj
        (pair(r, (map (scalarDomainMorphism (R := R) m)).obj c)) =
      (map (scalarDomainMorphism (R := R) m)).obj
        ((map (scalarMultiply (R := R) (P := P))).obj (pair(r, c))) := by
  obtain ⟨b, a⟩ := c
  rfl

/-- A morphism of total stacks carries the iterated point of a scalar and an action point to the
point with that scalar over the image of the action. -/
theorem scalarDomainMorphism_obj_iterate (m : P ⟶ Q) (γ : D(P) ⟶ totalStack P)
    (c : (D(P)).CoGrothendieck) (r : R.obj (op c.base)) :
    (map (scalarDomainMorphism (R := R) m)).obj ((map (scalarIterate γ)).obj (pair(r, c))) =
      (ι (D(Q)) c.base).obj (CategoricalPullback.mk (Discrete.mk r,
        (((γ ≫ totalStackMorphism m).app ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((γ ≫ totalStackMorphism m).app ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)) := by
  obtain ⟨b, a⟩ := c
  rfl

/-- The iterated point of a scalar and the image of `c` is the point with that scalar over the
action at the image of `c`. -/
theorem scalarIterate_obj_map (S : D(P) ⟶ D(Q)) (γ : D(Q) ⟶ totalStack Q)
    (c : (D(P)).CoGrothendieck) (r : R.obj (op c.base)) :
    (map (scalarIterate γ)).obj (pair(r, (map S).obj c)) =
      (ι (D(Q)) c.base).obj (CategoricalPullback.mk (Discrete.mk r,
        (((S ≫ γ).app ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((S ≫ γ).app ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)) := by
  obtain ⟨b, a⟩ := c
  rfl

end HodgeAtoms.Stack
