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

local notation "Pt(" E ", " b ", " r ", " e ")" =>
  (⟨b, CategoricalPullback.mk (Discrete.mk r, (e).base) e (Iso.refl _)⟩ : (D(E)).CoGrothendieck)

/-- The fibre component of the image of the point with scalar `t` over `e` is the point with
scalar `t` over the image of `e`. -/
theorem scalarDomainMorphism_obj_point_fiber (m : P ⟶ Q) (b : C) (e : (totalStack P).obj ⟨op b⟩)
    (t : R.obj (op b)) :
    ((map (scalarDomainMorphism (R := R) m)).obj (Pt(P, b, t, e))).fiber =
      CategoricalPullback.mk (Discrete.mk t,
        (((totalStackMorphism m).app ⟨op b⟩).toFunctor.obj e).base)
        (((totalStackMorphism m).app ⟨op b⟩).toFunctor.obj e) (Iso.refl _) := rfl

/-- The product point of `r` and the point with scalar `t` over `e` is the point with scalar
`r * t` over `e`. -/
theorem scalarMultiply_obj_point (b : C) (e : (totalStack P).obj ⟨op b⟩) (r t : R.obj (op b)) :
    (map (scalarMultiply (R := R) (P := P))).obj (pair(r, Pt(P, b, t, e))) =
      Pt(P, b, r * t, e) := rfl

/-- The iterated point of `r` and the point with scalar `t` over `e` is the point with scalar `r`
over the action of `t` on `e`. -/
theorem scalarIterate_obj_point (γ : D(P) ⟶ totalStack P) (b : C)
    (e : (totalStack P).obj ⟨op b⟩) (r t : R.obj (op b)) :
    (map (scalarIterate γ)).obj (pair(r, Pt(P, b, t, e))) =
      Pt(P, b, r, (γ.app ⟨op b⟩).toFunctor.obj (Pt(P, b, t, e)).fiber) := rfl

/-- The product point of `r` and the image of the point with scalar `t` over `e` is the point with
scalar `r * t` over the image of `e`. -/
theorem scalarMultiply_obj_map_point (m : P ⟶ Q) (b : C) (e : (totalStack P).obj ⟨op b⟩)
    (r t : R.obj (op b)) :
    (map (scalarMultiply (R := R) (P := Q))).obj
        (pair(r, (map (scalarDomainMorphism (R := R) m)).obj (Pt(P, b, t, e)))) =
      Pt(Q, b, r * t, ((totalStackMorphism m).app ⟨op b⟩).toFunctor.obj e) := rfl

/-- The iterated point of `r` and the image of the point with scalar `t` over `e` is the point with
scalar `r` over the action of `t` on the image of `e`. -/
theorem scalarIterate_obj_map_point (m : P ⟶ Q) (γ : D(Q) ⟶ totalStack Q) (b : C)
    (e : (totalStack P).obj ⟨op b⟩) (r t : R.obj (op b)) :
    (map (scalarIterate γ)).obj
        (pair(r, (map (scalarDomainMorphism (R := R) m)).obj (Pt(P, b, t, e)))) =
      Pt(Q, b, r, (γ.app ⟨op b⟩).toFunctor.obj
        (Pt(Q, b, t, ((totalStackMorphism m).app ⟨op b⟩).toFunctor.obj e)).fiber) := rfl

end HodgeAtoms.Stack
