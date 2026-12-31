module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_point_eqs

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map ι)

namespace HodgeAtoms.Stack

variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{1}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1, 2}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}

set_option quotPrecheck false

local notation "dom(" E ")" => (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E)).CoGrothendieck
local notation "pr(" E ")" => map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1}
  (scalarProdSnd R X) (totalStackProj E))
local notation "act(" L ")" => map (nativeScalarAction L)
local notation "tot(" m ")" => map (totalStackMorphism m)
local notation "scal(" m ")" => map (scalarDomainMorphism (R := R) m)
local notation "mult(" L ", " p ", " r ")" => nativeScalarMultiplicationAt L p r

variable {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (M : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ M)

local notation "𝓑" => coGrothendieckMapIso (totalStackEquivariance LP LQ M K)
local notation "Tₘ" => tot(M.toStrongTrans)
local notation "Sₘ" => scal(M.toStrongTrans)

variable {LP LQ} in
/-- The product point over the image of an action point is the image of the product point. -/
theorem ScalarMultiplicationAt.product_eq_map {c : dom(P)} {rc : R.obj (op c.base)}
    (NP : ScalarMultiplicationAt LP c rc)
    (NQ : ScalarMultiplicationAt LQ ((Sₘ).obj c) rc) : NQ.product = (Sₘ).obj NP.product :=
  NQ.product_eq.trans ((scalarMultiply_obj_map M.toStrongTrans c rc).trans
    (congrArg (Sₘ).obj NP.product_eq).symm)

variable {LP} in
/-- The image of the iterated point is the point with the outer scalar over the image of the
action. -/
theorem ScalarMultiplicationAt.map_iterated {c : dom(P)} {rc : R.obj (op c.base)}
    (NP : ScalarMultiplicationAt LP c rc) :
    (Sₘ).obj NP.iterated = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) c.base).obj
      (CategoricalPullback.mk (Discrete.mk rc,
        (((nativeScalarAction LP ≫ totalStackMorphism M.toStrongTrans).app
          ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((nativeScalarAction LP ≫ totalStackMorphism M.toStrongTrans).app
          ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)) :=
  (congrArg (Sₘ).obj NP.iterated_eq).trans
    (scalarDomainMorphism_obj_iterate M.toStrongTrans (nativeScalarAction LP) c rc)

variable {LQ} in
/-- The iterated point over the image of an action point is the point with the outer scalar over
the action at that image. -/
theorem ScalarMultiplicationAt.iterated_eq_point {c : dom(P)} {rc : R.obj (op c.base)}
   
    (NQ : ScalarMultiplicationAt LQ ((Sₘ).obj c) rc) :
    NQ.iterated = (ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) c.base).obj
      (CategoricalPullback.mk (Discrete.mk rc,
        (((scalarDomainMorphism (R := R) M.toStrongTrans ≫ nativeScalarAction LQ).app
          ⟨op c.base⟩).toFunctor.obj c.fiber).base)
        (((scalarDomainMorphism (R := R) M.toStrongTrans ≫ nativeScalarAction LQ).app
          ⟨op c.base⟩).toFunctor.obj c.fiber) (Iso.refl _)) :=
  NQ.iterated_eq.trans (scalarIterate_obj_map (scalarDomainMorphism (R := R) M.toStrongTrans)
    (nativeScalarAction LQ) c rc)

end HodgeAtoms.Stack
