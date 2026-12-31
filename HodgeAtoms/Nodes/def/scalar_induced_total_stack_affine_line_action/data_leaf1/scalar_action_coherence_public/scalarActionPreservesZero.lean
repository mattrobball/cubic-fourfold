module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_data

public noncomputable section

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
/-- The canonical vertical isomorphism from the scalar action on the zero-section object
to that zero-section object. It is the image in the total fibre of the inverse of the
strong monoidal scalar functor's unit comparison `0_x ⟶ s_* 0_x`. -/
def scalarActionPreservesZero (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (x : X.obj T) :
    act(T, s, scalarZeroObj L T.as.unop x) ≅ scalarZeroObj L T.as.unop x :=
  let c := (ι X T.as.unop).obj x
  letI := L.monoidal c
  letI := L.scalarMonoidal c s
  (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).mapIso
    (Functor.Monoidal.εIso (L.scalar c s)).symm

-- The native modification components at points with identity base comparisons.












end HodgeAtoms.Stack
