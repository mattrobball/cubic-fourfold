module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.cell_fibre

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

local notation "pP(" r ", " e ")" => (CategoricalPullback.mk (Discrete.mk r, (e).base) e (Iso.refl _) :
  (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd R X) (totalStackProj P)).obj _)
local notation "pQ(" r ", " e ")" => (CategoricalPullback.mk (Discrete.mk r, (e).base) e (Iso.refl _) :
  (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1} (scalarProdSnd R X) (totalStackProj Q)).obj _)

/-- The cell law at scalar points given by equations. Let `mP` and `nP` be the points of the
source scalar domain with coefficients `rc * t` over `e` and `rc` over `t • e`, and let `mQ` and
`nQ` be the corresponding points over the image of `e`. Then the equivariance comparison at `mP`,
the action of the identity and the target multiplication cell compose to the same arrow as the
image of the source multiplication cell, the equivariance comparison at `nP` and the action of
the arrow with coefficient `rc` given by the equivariance comparison at `t`. -/
theorem totalScalarMul_explicit_cell
    {β : ∀ y : dom(P), (Tₘ).obj (act(LP).obj y) ⟶ act(LQ).obj ((Sₘ).obj y)}
    (hβ : ∀ y, HEq (β y) ((𝓑).hom.app y))
    (b : C) (e : (totalStack P).obj ⟨op b⟩) (t rc : R.obj (op b))
    {mP nP : dom(P)} {mQ nQ : dom(Q)}
    (hmP : mP = Pt(P, b, rc * t, e))
    (hnP : nP = Pt(P, b, rc, ((nativeScalarAction LP).app ⟨op b⟩).toFunctor.obj (pP(t, e))))
    (hmQ : mQ = Pt(Q, b, rc * t, ((totalStackMorphism M.toStrongTrans).app ⟨op b⟩).toFunctor.obj e))
    (hnQ : nQ = Pt(Q, b, rc, ((nativeScalarAction LQ).app ⟨op b⟩).toFunctor.obj (pQ(t, ((totalStackMorphism M.toStrongTrans).app ⟨op b⟩).toFunctor.obj e))))
    {v : (Sₘ).obj mP ⟶ mQ} (hv : HEq v (𝟙 ((Sₘ).obj (Pt(P, b, rc * t, e)))))
    {gP : (act(LP)).obj mP ⟶ (act(LP)).obj nP}
    (hgP : HEq gP ((ι (totalStack P) b).map
      (((nativeScalarMul LP).hom.as.app ⟨op b⟩).toNatTrans.app
        (CategoricalPullback.mk (Discrete.mk rc, e.base) (pP(t, e)) (Iso.refl _)))))
    {gQ : (act(LQ)).obj mQ ⟶ (act(LQ)).obj nQ}
    (hgQ : HEq gQ ((ι (totalStack Q) b).map
      (((nativeScalarMul LQ).hom.as.app ⟨op b⟩).toNatTrans.app
        (CategoricalPullback.mk (Discrete.mk rc, (((totalStackMorphism M.toStrongTrans).app ⟨op b⟩).toFunctor.obj e).base) (pQ(t, ((totalStackMorphism M.toStrongTrans).app ⟨op b⟩).toFunctor.obj e)) (Iso.refl _)))))
    {i : (Sₘ).obj nP ⟶ nQ}
    (hi : HEq i ((ι (TauCeti.Stack.twoFiberProduct.{2, 1, 0, 1}
        (scalarProdSnd R X) (totalStackProj Q)) b).map
      (scalarPointMap ⟨op b⟩ rc
        (((totalStackEquivariance LP LQ M K).hom.as.app ⟨op b⟩).toNatTrans.app (pP(t, e)))))) :
    β mP ≫ (act(LQ)).map v ≫ gQ = (Tₘ).map gP ≫ β nP ≫ (act(LQ)).map i := by
  refine cellFamily_fibre_of_ends (nativeScalarAction LP) (totalStackMorphism M.toStrongTrans)
    (scalarDomainMorphism (R := R) M.toStrongTrans) (nativeScalarAction LQ)
    (totalStackEquivariance LP LQ M K) hβ (b := b) (pP(rc * t, e))
    (pP(rc, ((nativeScalarAction LP).app ⟨op b⟩).toFunctor.obj (pP(t, e))))
    (totalStackScalarComparison_mul LP LQ M K ⟨op b⟩ rc t e) _ _ _
    ?hs1 ?hs2 ?hu ?ht1 ?ht2 ?hd1 ?hd2 ?hd3 ?hd4 ?hd5 ?hc1 ?hc2 ?hp ?hq ?hr hmP hnP hmQ hnQ hv hgP hgQ hi
  case hs1 => exact rfl
  case hs2 => exact rfl
  case hu => exact rfl
  case ht1 => exact rfl
  case ht2 => exact rfl
  case hd1 => exact rfl
  case hd2 => exact rfl
  case hd3 => exact rfl
  case hd4 => exact rfl
  case hd5 => exact rfl
  case hc1 => exact HEq.rfl
  case hc2 => exact HEq.rfl
  case hp => exact HEq.rfl
  case hq => exact HEq.rfl
  case hr => exact HEq.rfl

end HodgeAtoms.Stack
