module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)


local notation "E" => totalStack P

local notation "point(" T ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk s, (e).base) e (Iso.refl _) : (D).obj T)


local notation "act(" T ", " s ", " e ")" =>
  (nativeScalarActionApp L (T).as.unop).obj point(T, s, e)

/- The arrow induced by scalar action has identity scalar component, base
component `k.base`, and total-stack component `k`. -/
set_option backward.isDefEq.respectTransparency false in
def scalarActionOnArrow (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as)
    {e e' : (E).obj T} (k : e ⟶ e') : act(T, s, e) ⟶ act(T, s, e') :=
  (nativeScalarActionApp L T.as.unop).map (scalarPointMap T s k)



-- The native modification components at points with identity base comparisons.












end HodgeAtoms.Stack
