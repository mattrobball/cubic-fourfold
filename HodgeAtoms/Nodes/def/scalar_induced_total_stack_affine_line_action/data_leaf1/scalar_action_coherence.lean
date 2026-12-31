module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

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

set_option backward.isDefEq.respectTransparency false in
def scalarPointMap (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as)
    {e e' : (E).obj T} (k : e ⟶ e') :
    point(T, s, e) ⟶ point(T, s, e') :=
  ⟨(𝟙 _, k.base), k, by
    change k.base ≫ 𝟙 _ = 𝟙 _ ≫ k.base
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩


/- The arrow induced by scalar action has identity scalar component, base
component `k.base`, and total-stack component `k`. -/



-- The native modification components at points with identity base comparisons.












end HodgeAtoms.Stack
