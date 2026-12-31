module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.multiplicative_scalar_restriction_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public section

universe u v w u' v'

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Identity arrows between and after three composable arrows can be dropped from
their composite. -/
theorem compSquare_drop_id {E : Type*} [Category* E] {x y z w : E} (f : x ⟶ y)
    (g : y ⟶ z) (h : z ⟶ w) : f ≫ 𝟙 y ≫ g ≫ 𝟙 z ≫ h ≫ 𝟙 w = f ≫ g ≫ h := by
  simp

variable {C : Type u} [Category.{v} C] (R : Cᵒᵖ ⥤ RingCat.{w})

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection R).toFunctor
set_option quotPrecheck false in
local notation "scal[" b ", " s "]" =>
  (show (multiplicativeScalarRestrictionSection R).toFunctor.obj b ⟶
      (multiplicativeScalarRestrictionSection R).toFunctor.obj b from
    (Grothendieck.ι (scalarMonoids R) b).map
      (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s))

/-- Morphisms of the scalar Grothendieck category are determined by their base arrow and
their scalar. -/
theorem scalarHom_ext {X Y : Grothendieck (scalarMonoids R)} (f g : X ⟶ Y)
    (hb : f.base = g.base)
    (hf : (show R.obj Y.base from f.fiber) = (show R.obj Y.base from g.fiber)) : f = g := by
  refine Grothendieck.ext f g hb ?_
  rw [eqToHom_singleObj]
  exact (mul_one (show R.obj Y.base from f.fiber)).trans hf

/-- The scalar of the action of `s` is `s`. -/
theorem scalarHom_scal_fiber (b : Cᵒᵖ) (s : R.obj b) :
    (show R.obj b from (scal[b, s]).fiber) = s := by
  change (show R.obj b from (eqToHom _ ≫ (show SingleObj.star (R.obj b) ⟶
    SingleObj.star (R.obj b) from s))) = s
  rw [eqToHom_singleObj]
  exact mul_one s

theorem scalarHom_one (b : Cᵒᵖ) : scal[b, (1 : R.obj b)] = 𝟙 _ :=
  (Grothendieck.ι (scalarMonoids R) b).map_id _

theorem scalarHom_mul (b : Cᵒᵖ) (s t : R.obj b) :
    scal[b, s * t] = scal[b, t] ≫ scal[b, s] :=
  (Grothendieck.ι (scalarMonoids R) b).map_comp
    (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from t)
    (show SingleObj.star (R.obj b) ⟶ SingleObj.star (R.obj b) from s)

theorem scalarHom_pure {b c : Cᵒᵖ} (g : b ⟶ c) (s : R.obj b) :
    scal[b, s] ≫ (pur).map g = (pur).map g ≫ scal[c, R.map g s] := by
  refine scalarHom_ext R _ _ ((Category.id_comp g).trans (Category.comp_id g).symm) ?_
  erw [scalarAction_fiber_comp, scalarAction_fiber_comp]
  erw [scalarHom_scal_fiber, scalarHom_scal_fiber]
  change (1 : R.obj c) * R.map g s = R.map g s * R.map (𝟙 c) (1 : R.obj c)
  rw [map_one, mul_one, one_mul]

theorem scalarHom_factor {b c : Cᵒᵖ} (f : (pur).obj b ⟶ (pur).obj c) :
    (pur).map f.base ≫ scal[c, f.fiber] = f := by
  refine scalarHom_ext R _ _ (Category.comp_id (X := b) (Y := c) f.base) ?_
  erw [scalarAction_fiber_comp]
  erw [scalarHom_scal_fiber]
  change (show R.obj c from f.fiber) * R.map (𝟙 c) (1 : R.obj c) = f.fiber
  rw [map_one, mul_one]

end HodgeAtoms.Stack
