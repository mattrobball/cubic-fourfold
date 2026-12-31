module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp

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
local notation "unitAt(" T ", " e ")" => (nativeScalarOneIsoApp L T e).inv
local notation "M[" T ", " s ", " t ", " e "]" =>
  (nativeScalarMulIsoApp L T
    (CategoricalPullback.mk (Discrete.mk s, (e).base)
      point(T, t, e)
      (Iso.refl _) : (D₂).obj T)).hom

local notation "incl[" T ", " x "]" => ι ((ι X (T).as.unop).op.toPseudofunctor.comp P) x


set_option backward.isDefEq.respectTransparency false in
/- In the total pseudofunctor of an `O`-linear Picard stack `L`, the native
scalar action is induced by the scalar functors of `L`. Its multiplication
modification followed by its unit comparison at scalar `1` is the arrow
induced by `1 * s = s`. -/
theorem scalarAction_leftUnit
    (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (E).obj T) :
    M[T, 1, s, e] ≫ unitAt(T, act(T, s, e)) =
      eqToHom (congrArg (fun r => act(T, r, e)) (one_mul s)) := by
  obtain ⟨x, p⟩ := e
  let c := (ι X T.as.unop).obj x
  let I := incl[T, x]
  change I.map ((L.scalarMul c 1 s).hom.app p) ≫
      I.map ((L.scalarOne c).hom.app ((L.scalar c s).obj p)) =
    eqToHom (congrArg (fun a => I.obj ((L.scalar c a).obj p)) (one_mul s))
  simpa only [Functor.map_comp, eqToHom_map] using
    congrArg (fun k => I.map k) (L.one_mul c s p)









end HodgeAtoms.Stack
