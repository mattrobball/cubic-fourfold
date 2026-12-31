module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp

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

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P

local notation "point(" T ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk s, (e).base) e (Iso.refl _) : (D).obj T)


local notation "act(" T ", " s ", " e ")" =>
  (nativeScalarActionApp L (T).as.unop).obj point(T, s, e)

/- The arrow induced by scalar action has identity scalar component, base
component `k.base`, and total-stack component `k`. -/



-- The native modification components at points with identity base comparisons.
local notation "zeroAt(" T ", " e ")" => (nativeScalarZeroIsoApp L T e).hom
local notation "M[" T ", " s ", " t ", " e "]" =>
  (nativeScalarMulIsoApp L T
    (CategoricalPullback.mk (Discrete.mk s, (e).base)
      point(T, t, e)
      (Iso.refl _) : (D₂).obj T)).hom

local notation "incl[" T ", " x "]" => ι ((ι X (T).as.unop).op.toPseudofunctor.comp P) x







set_option backward.isDefEq.respectTransparency false in
theorem scalarAction_leftZero
    (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (E).obj T) :
    M[T, 0, s, e] ≫ zeroAt(T, act(T, s, e)) =
      eqToHom (congrArg (fun r => act(T, r, e)) (zero_mul s)) ≫ zeroAt(T, e) := by
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let I := incl[T, x]
  change I.map ((L.scalarMul c 0 s).hom.app p) ≫
      I.map ((L.scalarZero c).hom.app ((L.scalar c s).obj p)) =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (zero_mul s)) ≫
      I.map ((L.scalarZero c).hom.app p)
  simpa only [Functor.map_comp, eqToHom_map] using
    congrArg (fun k => I.map k) (L.zero_mul c s p)




end HodgeAtoms.Stack
