module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_explicit_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_cell_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_mul_cell_points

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

local notation "Pt(" E ", " b ", " r ", " e ")" =>
  (⟨b, CategoricalPullback.mk (Discrete.mk r, (e).base) e (Iso.refl _)⟩ : dom(E))

/-- The cell law for native multiplication data: over the point with scalar `t` over `e`, the
equivariance comparison at the product point followed by the target cell is the image of the source
cell followed by the equivariance comparison at the iterated point. -/
theorem totalScalarMul_cell_at
    {β : ∀ y : dom(P), (Tₘ).obj (act(LP).obj y) ⟶ act(LQ).obj ((Sₘ).obj y)}
    (hβ : ∀ y, HEq (β y) ((𝓑).hom.app y))
    (b : C) (e : (totalStack P).obj ⟨op b⟩) (t rc : R.obj (op b))
    (NP : ScalarMultiplicationAt LP (Pt(P, b, t, e)) rc)
    (NQ : ScalarMultiplicationAt LQ ((Sₘ).obj (Pt(P, b, t, e))) rc)
    {v : (Sₘ).obj NP.product ⟶ NQ.product}
    (hv : HEq v (𝟙 ((Sₘ).obj NP.product)))
    {i : (Sₘ).obj NP.iterated ⟶ NQ.iterated}
    (hi : HEq i ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) b).map
      (scalarPointMap ⟨op b⟩ rc
        (((totalStackEquivariance LP LQ M K).hom.as.app ⟨op b⟩).toNatTrans.app
        (CategoricalPullback.mk (Discrete.mk t, e.base) e (Iso.refl _)))))) :
    β NP.product ≫ act(LQ).map v ≫ NQ.cell =
      (Tₘ).map NP.cell ≫ β NP.iterated ≫ act(LQ).map i := by
  have hmP := NP.product_eq.trans (scalarMultiply_obj_point b e rc t)
  have hnP := NP.iterated_eq.trans (scalarIterate_obj_point (nativeScalarAction LP) b e rc t)
  have hmQ := NQ.product_eq.trans (scalarMultiply_obj_map_point M.toStrongTrans b e rc t)
  have hnQ := NQ.iterated_eq.trans
    (scalarIterate_obj_map_point M.toStrongTrans (nativeScalarAction LQ) b e rc t)
  exact totalScalarMul_explicit_cell LP LQ M K hβ b e t rc hmP hnP hmQ hnQ
    (hv.trans (congr_arg_heq (fun y => 𝟙 ((Sₘ).obj y)) hmP)) NP.cell_heq_component
    (NQ.cell_heq_component.trans (heq_nativeScalarMul_component LQ (b := b) rc
      (scalarDomainMorphism_obj_point_fiber M.toStrongTrans b e t))) hi

end HodgeAtoms.Stack
